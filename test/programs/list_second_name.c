typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_pop(Table *_Nonnull table)
{
    Entry *entry = table->head;
    if (entry != nullptr) {
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

void table_kill(Table *_Nonnull table) // error: table->head may point to a freed node of the list of Entry
{
    Table *other = table;
    Entry *entry = table->head;
    if (entry != nullptr) {
        free(entry->data);
        free(entry);
        if (other->head != nullptr) {
            other->head->key = 0; // error: other->head may point to freed memory where it's dereferenced
        }
    }
    free(table);
}
